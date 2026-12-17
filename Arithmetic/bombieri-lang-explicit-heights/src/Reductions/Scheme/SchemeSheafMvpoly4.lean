import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq10
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeISupMem
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace AuxNs6572

theorem of_scheme_lem_429 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor

theorem of_scheme_lem_251 {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact of_scheme_lem_429 e.inv

theorem of_scheme_sheaf_lem_34 {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : AuxNs5124 π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := aux_lem_32509.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact of_scheme_lem_429 π

theorem AuxNs5124.aux_lem_606 {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : AuxNs5124 π I) :
    AlgebraicGeometry.IsNoetherian X' :=
  of_scheme_sheaf_lem_34 h

instance h_step_50256 (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (schemeDef_223 k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact of_scheme_lem_251
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm

theorem of_scheme_lem_512 {X : Scheme.{u}} (B : AuxStruct71 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.auxDef_136 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact of_scheme_lem_251 B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @of_scheme_sheaf_lem_34 (B.auxDef_136 n) (B.auxDef_136 (n + 1)) (ih (le_of_lt hn)) _ _
      (B.aux_lem_28122 n hn)

instance AuxStruct71.h_step_20388 {X : Scheme.{u}} (B : AuxStruct71 X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.top :=
  of_scheme_lem_512 B B.length le_rfl

theorem of_scheme_lem_173 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) (i : ℕ)
    (hi : i ≤ S.aux_sym_272) :
    AlgebraicGeometry.IsNoetherian (S.aux_sym_217 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have : AlgebraicGeometry.IsNoetherian S.aux_sym_2645 :=
      h_step_50256 k (ULift.{u, 0} (Fin S.dim))
    exact of_scheme_lem_251 S.aux_sym_5623.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < S.aux_sym_272 := hi
    exact @of_scheme_sheaf_lem_34 (S.aux_sym_217 n) (S.aux_sym_217 (n + 1)) (ih (le_of_lt hn)) _ _
      (S.aux_sym_5623.aux_lem_28122 n hn)

theorem aux_lem_8789 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_29 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ i hi
  exact of_scheme_lem_173 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) i hi

end AuxNs6572
