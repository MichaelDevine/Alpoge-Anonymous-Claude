import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapLe2
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafList5
import Reductions.Scheme.SchemeSheafList51
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace AuxNs6572

def schemeSheafRingHomDef_2 : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.aux_sym_535 = pB →
      ∀ (aux_sym_4484 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@AuxNs6492.mk T.base T.instField B pB aux_sym_4484 T.mult EB).AuxNs91 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f)),
          IsPullback a b' b (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), aux_sym_9990 (A.comap a) y = aux_sym_9990 A (a y)

instance h_step_36050 (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (schemeRingHomDef_25 k L f)) :=
  inferInstance

private theorem of_sheaf_ring_hom_lem_4 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u})
    (h_step_26621 : schemeSheafRingHomDef_2.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E')
    (hT' : AuxNs982.AuxNs526 ((T.aux_sym_125 L f).aux_sym_5079 E')) :
    AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
      (auxDef_8669 hinv ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71
      (auxDef_8669 hinv T).toAuxStruct71 := by
  have : AlgebraicGeometry.Flat (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
    inferInstance
  have h_step_53778 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.aux_sym_535 = pB →
      ∀ (aux_sym_4484 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@AuxNs6492.mk T.base T.instField B pB aux_sym_4484 T.mult EB).AuxNs91 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f)),
          IsPullback a b' b (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), aux_sym_9990 (A.comap a) z = aux_sym_9990 A (a z) :=
    h_step_26621 T hT.valid L f
  exact of_scheme_sheaf_lem_12 h_step_702 hinv T
    (pullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) L
    (pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
    (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) E' hT hE.symm hT' h_step_53778

theorem aux_lem_7564
    (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u})
    (h_step_26621 : schemeSheafRingHomDef_2.{u}) (P : ℕ → Prop) :
    AuxNs982.SchemeSheafRingHomStruct P (auxDef_8669 hinv) := by
  have h_step_7790 := aux_lem_19027 h_step_702 hinv
  have aux_sym_8036 : ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i : ℕ, i < (auxDef_8669 hinv T).length →
        (auxDef_8669 hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_31 _).mp
      (aux_lt_lem_229 h_step_702 hinv T hT i hi)
  refine
    { h_step_42459 := fun T hT _ => h_step_7790.h_step_42459 T hT
      cert := fun T hT _ => h_step_7790.cert T hT
      base_change := ?_
      fld_2766 := ?_
      center_eq := fun T hT _ => h_step_7790.center_eq T hT
      h_step_19186 := fun T hT _ => h_step_7790.h_step_19186 T hT
      aux_le_lem_1333 := fun T hT _ => h_step_7790.aux_le_lem_1333 T hT
      h_step_48904 := fun T hT _ => h_step_7790.h_step_48904 T hT
      center_nonempty := fun T hT _ => h_step_7790.center_nonempty T hT
      aux_sym_1737 := fun T hT _ => h_step_7790.aux_sym_1737 T hT
      fld_2714 := ?_
      fld_1639 := ?_
      fld_2097 := fun T hT _ => h_step_7790.fld_2097 T hT }
  · intro T hT _ L instL h_step_34041 f E' hE hT' _
    exact of_sheaf_ring_hom_lem_4 h_step_702 hinv h_step_26621 T hT L f E' hE hT'
  · intro T hT _ L instL h_step_34041 f E' hE hT' _
    exact (of_sheaf_ring_hom_lem_4 h_step_702 hinv h_step_26621 T hT L f E' hE
      hT').of_scheme_lem_375 (aux_sym_8036 T hT)
  · intro T hT _ Y q h h_step_21343 hq E' hE hT' _
    exact of_scheme_sheaf_lem_46 h_step_702 hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h h_step_21343 h_step_34986 hq E' hE hT' _
    exact (of_scheme_sheaf_lem_46 h_step_702 hinv T hT Y q h hq E' hE
      hT').of_scheme_lem_375 (aux_sym_8036 T hT)

end AuxNs6572
