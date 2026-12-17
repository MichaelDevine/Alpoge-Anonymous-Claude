import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafRingHom3
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxNs3259 (T : AuxNs6492.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) where
  scheme_fld_23 : Scheme.{u}
  scheme_fld_5 : Scheme.{u}
  aux_sym_1010 : scheme_fld_23 ⟶ T.scheme
  aux_sym_535 : scheme_fld_23 ⟶ Spec (CommRingCat.of T.base)
  ideal : scheme_fld_23.IdealSheafData
  mult : ℕ
  boundary : List scheme_fld_23.IdealSheafData
  left : scheme_fld_5 ⟶ scheme_fld_23
  top : scheme_fld_5 ⟶ Y
  fld_2102 : aux_sym_1010 ≫ T.aux_sym_535 = aux_sym_535
  dim_le : schemeDef_59 scheme_fld_23 ≤ T.dim
  isPullback : IsPullback left top aux_sym_1010 g
  valid : (AuxNs6492.mk T.base scheme_fld_23 aux_sym_535 ideal mult boundary).AuxNs91

namespace AuxNs3259

variable {T : AuxNs6492.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

abbrev aux_decl_73 (S : AuxNs3259 T g) : AuxNs6492.{u} :=
  AuxNs6492.mk T.base S.scheme_fld_23 S.aux_sym_535 S.ideal S.mult S.boundary

abbrev schemeSheafListDef_21 (S : AuxNs3259 T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (E : List S.scheme_fld_5.IdealSheafData) :
    AuxNs6492.{u} :=
  (S.aux_decl_73.aux_sym_4451 S.scheme_fld_5 k' (S.top ≫ q) S.left).aux_sym_5079 E

theorem comap_eq_of_sheaf_lem_10 (S : AuxNs3259 T g) (hT : T.AuxNs91)
    (hg : schemeSheafListDef_19 T g) (A : S.scheme_fld_23.IdealSheafData) (y : ↥S.scheme_fld_5) :
    aux_sym_9990 (A.comap S.left) y = aux_sym_9990 A (S.left.base y) := by
  have aux_sym_1515 :
      (AuxNs6492.mk T.base S.scheme_fld_23 S.aux_sym_535 S.ideal T.mult S.boundary).AuxNs91 :=
    { charZero := S.valid.charZero
      fld_2769 := S.valid.fld_2769
      fld_1223 := S.valid.fld_1223
      one_le_mult := hT.one_le_mult
      fld_16 := S.valid.fld_16
      smooth := S.valid.smooth
      aux_sym_2968 := S.valid.aux_sym_2968 }
  exact hg S.scheme_fld_23 S.aux_sym_1010 S.aux_sym_535 S.ideal S.boundary aux_sym_1515 S.fld_2102
    S.scheme_fld_5 S.left S.top S.isPullback A y

theorem comap_le_of_sheaf_lem_4 (S : AuxNs3259 T g) (hT : T.AuxNs91)
    (hg : schemeSheafListDef_19 T g) (A : S.scheme_fld_23.IdealSheafData) (c : ℕ∞)
    (hA : ∀ x : ↥S.scheme_fld_23, aux_sym_9990 A x ≤ c) (y : ↥S.scheme_fld_5) :
    aux_sym_9990 (A.comap S.left) y ≤ c := by
  rw [S.comap_eq_of_sheaf_lem_10 hT hg A y]
  exact hA (S.left.base y)

theorem aux_lem_25457 (S : AuxNs3259 T g) [AlgebraicGeometry.Flat g] :
    AlgebraicGeometry.Flat S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) S.isPullback.flip ‹AlgebraicGeometry.Flat g›

end AuxNs3259

def schemeSheafListDef_41 (T : AuxNs6492.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : AuxNs3259 T g) (E : List S.scheme_fld_5.IdealSheafData),
    AuxNs6492.AuxNs1775 (List.map (fun D => D.comap S.left) S.boundary) E →
    (S.schemeSheafListDef_21 k' q E).AuxNs91 →
      sheafListDef_9 E (S.ideal.comap S.left)
        = (sheafListDef_9 S.boundary S.ideal).comap S.left

def schemeSheafListDef_51 (F : AuxNs588.{u}) (n : ℕ) (T : AuxNs6492.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : AuxNs3259 T g),
    (∀ x : ↥S.scheme_fld_23, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) →
    ∀ (E : List S.scheme_fld_5.IdealSheafData),
      AuxNs6492.AuxNs1775 (List.map (fun D => D.comap S.left) S.boundary) E →
      (S.schemeSheafListDef_21 k' q E).AuxNs91 →
      schemeDef_59 S.scheme_fld_5 ≤ n →
        AuxNs3978 S.left (F (S.schemeSheafListDef_21 k' q E)).toAuxStruct71 (F S.aux_decl_73).toAuxStruct71

def schemeSheafListDef_35 (τ : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : AuxNs3259 T g),
    AuxNs982.AuxNs526 S.aux_decl_73 →
    ∀ (E : List S.scheme_fld_5.IdealSheafData),
      AuxNs6492.AuxNs1775 (List.map (fun D => D.comap S.left) S.boundary) E →
      AuxNs982.AuxNs526 (S.schemeSheafListDef_21 k' q E) →
        AuxNs3978 S.left
          (auxDef_8669 τ (S.schemeSheafListDef_21 k' q E)).toAuxStruct71
          (auxDef_8669 τ S.aux_decl_73).toAuxStruct71

structure SchemeStruct10 (τ : SchemeSheafListStruct6.{u}) (F : AuxNs588.{u}) (n : ℕ)
    (T : AuxNs6492.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) : Prop where
  rule : schemeSheafListDef_51 F n T g k' q
  flat : AlgebraicGeometry.Flat g
  fld_1203 : schemeSheafListDef_35 τ T g k' q
  fld_2783 : schemeSheafListDef_41 T g k' q
  order : schemeSheafListDef_19 T g

end AuxNs6572

end
