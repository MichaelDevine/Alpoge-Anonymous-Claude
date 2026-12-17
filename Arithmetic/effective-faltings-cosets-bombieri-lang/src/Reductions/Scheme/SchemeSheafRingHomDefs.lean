import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption3
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxNs4678 : Prop where
  aux_sym_958 : schemeSheafOptionDef.{u}
  fld_1045 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
      AuxNs3933 T.aux_sym_535 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → aux_sym_9990 J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      schemeSheafComapDef_21 π Z ^ c * J' = J.comap π →
    ∀ C' : Set ↥X', AuxNs1347 C' (↑(schemeSheafComapDef_21 π Z).support : Set ↥X') →
      ¬ C' ⊆ (↑J'.support : Set ↥X')
  fld_576 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (I : T.scheme.IdealSheafData) (y : ↥(T.aux_sym_125 L f).scheme),
      aux_sym_9990 (I.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))) y =
        aux_sym_9990 I ((pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)).base y)
  fld_2352 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
      AuxNs3933 T.aux_sym_535 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → aux_sym_9990 J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      schemeSheafComapDef_21 π Z ^ c * J' = J.comap π →
    ∀ x' : ↥X', x' ∈ (schemeSheafComapDef_21 π Z).support → aux_sym_9990 J' x' ≤ (c : ℕ∞)
  fld_1603 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
      (T.aux_sym_125 L f).AuxNs91 →
    ∀ M N : T.scheme.IdealSheafData,
      AuxNs6137 T.boundary T.ideal M N →
      AuxNs6137 (T.aux_sym_125 L f).boundary (T.aux_sym_125 L f).ideal
        (M.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
        (N.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
  fld_1250 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      (T.aux_sym_1880 Y q h).AuxNs91 →
    ∀ M N : T.scheme.IdealSheafData,
      AuxNs6137 T.boundary T.ideal M N →
      AuxNs6137 (T.aux_sym_1880 Y q h).boundary (T.aux_sym_1880 Y q h).ideal
        (M.comap h) (N.comap h)
  fld_1749 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∃ M N : T.scheme.IdealSheafData, AuxNs6137 T.boundary T.ideal M N
  fld_909 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ M N M' N' : T.scheme.IdealSheafData,
      AuxNs6137 T.boundary T.ideal M N →
      AuxNs6137 T.boundary T.ideal M' N' →
      M = M' ∧ N = N'
  fld_621 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
      AuxNs3933 T.aux_sym_535 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
    ∀ D ∈ T.boundary,
    ∀ C' : Set ↥X', AuxNs1347 C' (↑(schemeSheafDef_9 π Z D).support : Set ↥X') →
      ∃ (η' : ↥X') (C : Set ↥T.scheme),
        C' = closure {η'} ∧
        η' ∉ (schemeSheafComapDef_21 π Z).support ∧
        AuxNs1347 C (↑D.support : Set ↥T.scheme) ∧
        ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
        C = closure {π.base η'}
  fld_1983 : AuxNs4130.{u}

end AuxNs6572

end
