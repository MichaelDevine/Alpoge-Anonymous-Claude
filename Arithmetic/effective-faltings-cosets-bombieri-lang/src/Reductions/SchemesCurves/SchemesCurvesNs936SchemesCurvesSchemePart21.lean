import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_scheme_lem_724 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor

theorem schemes_curves_prop_of_scheme_lem_420 {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact schemes_curves_prop_of_scheme_lem_724 e.inv

theorem schemes_curves_prop_of_ideal_scheme_lem_56 {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : SchemesCurvesNs742 π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := schemes_curves_eq_lem_3982.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact schemes_curves_prop_of_scheme_lem_724 π

theorem SchemesCurvesNs742.schemes_curves_eq_lem_40 {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : SchemesCurvesNs742 π I) :
    AlgebraicGeometry.IsNoetherian X' :=
  schemes_curves_prop_of_ideal_scheme_lem_56 h

instance h_step_hyp_56766 (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (schemeDef_222 k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact schemes_curves_prop_of_scheme_lem_420
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm

theorem schemes_curves_prop_of_scheme_lem_856 {X : Scheme.{u}} (B : SchemesCurvesNs174 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.IsAbsEqPred4 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact schemes_curves_prop_of_scheme_lem_420 B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @schemes_curves_prop_of_ideal_scheme_lem_56 (B.IsAbsEqPred4 n) (B.IsAbsEqPred4 (n + 1)) (ih (le_of_lt hn)) _ _
      (B.schemes_curves_prop_lem_1402 n hn)

instance SchemesCurvesNs174.val_fld_2542 {X : Scheme.{u}} (B : SchemesCurvesNs174 X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.top :=
  schemes_curves_prop_of_scheme_lem_856 B B.length le_rfl

theorem schemes_curves_prop_of_scheme_lem_296 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (i : ℕ)
    (hi : i ≤ S.mvpolyPolySuppDef) :
    AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have : AlgebraicGeometry.IsNoetherian S.schemeDef_56 :=
      h_step_hyp_56766 k (ULift.{u, 0} (Fin S.dim))
    exact schemes_curves_prop_of_scheme_lem_420 S.schemesCurvesDef_470.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < S.mvpolyPolySuppDef := hi
    exact @schemes_curves_prop_of_ideal_scheme_lem_56 (S.artinGaloisDef_40 n) (S.artinGaloisDef_40 (n + 1)) (ih (le_of_lt hn)) _ _
      (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 n hn)

theorem schemes_curves_prop_lem_414 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred8 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ i hi
  exact schemes_curves_prop_of_scheme_lem_296 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) i hi

end SchemesCurvesNs936
