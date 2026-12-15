import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

structure SchemesCurvesNs356 : Prop where
  val_fld_2936 :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      SchemesCurvesBaseNs2 p Z E → SchemesCurvesNs742 π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, idealIdealDef_62 A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ IsIdealAbsIdealIffPred2 A μ →
        idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, SchemesCurvesNs646 k p A μ H →
          SchemesCurvesNs646 k (π ≫ p) A₁ μ (idealIdealSchemeDef_4 π Z H)
  val_fld_592 :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), SchemesCurvesNs742 π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ IsIdealAbsIdealIffPred2 A μ →
        IsIdealAbsIdealIffPred2 A₁ μ ⊆ (⇑π.base) ⁻¹' IsIdealAbsIdealIffPred2 A μ
  val_fld_4482 :
    ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → ∀ (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.toSchemesCurvesNs174.length →
      schemeSchemeDef_8 (s.toSchemesCurvesNs174.IsAbsEqPred4 i) ≤ T.dim
  val_fld_6400 :
    ∀ (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs),
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : SchemesCurvesNs346.SchemesCurvesNs352 T,
        SchemesCurvesNs346.IdealStruct76 T D core_arithmetic_eq_lem_15176.val_fld_6262
          (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T)
  val_fld_4002 :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      SchemesCurvesNs108 p (H :: N) → SchemesCurvesBaseNs2 p Z N → H ≤ Z →
      SchemesCurvesBaseNs2 p Z (H :: N)
  val_fld_2082 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.toSchemesCurvesNs174.length →
      (T.artinGaloisDef_40 s i).CoreArithmeticModelNs
  schemes_curves_le_lem_106 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.toSchemesCurvesNs174.length →
        ∀ x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (T.mult : ℕ∞)
  schemes_curves_le_lem_278 :
    ∀ (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs),
      schemeSchemeDef_8 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme ≤ T.dim
  val_fld_5128 :
    ∀ (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs),
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
        (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T) →
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).CoreArithmeticModelNs
  val_fld_3488 :
    ∀ (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs),
      SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
        (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52],
        SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).base
          (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal (SchemesCurvesNs504.schemesCurvesDef_746 T)
          (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176)
  val_fld_4582 :
    ∀ (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs),
      SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
        (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T) →
      SchemesCurvesNs108 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
        [SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176]
  val_fld_6468 : SchemesCurvesStruct16.{u}

theorem SchemesCurvesNs356.schemes_curves_le_lem_348 (hf : SchemesCurvesNs356.{u}) {S : SchemesCurvesNs932.{u}} (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    schemeSchemeDef_8 (s.obj i) ≤ S.dim :=
  hf.val_fld_4482 S core_arithmetic_eq_lem_15176 s.schemesCurvesDef_138 i (by simpa using hi)

theorem SchemesCurvesNs356.schemes_curves_le_of_ideal_lem_74 (hf : SchemesCurvesNs356.{u}) {T S : SchemesCurvesNs932.{u}} (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.schemes_curves_le_lem_348 core_arithmetic_eq_lem_15176 s s.length le_rfl) hdim

private theorem schemes_curves_prop_of_ideal_scheme_lem_350 {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : SchemesCurvesNs646 k p A m H) :
    SchemesCurvesNs646 k q A m H := by
  subst h
  exact hH

theorem SchemesCurvesNs356.schemes_curves_prop_of_ideal_lem_258 (hf : SchemesCurvesNs356.{u}) {T : SchemesCurvesNs932.{u}}
    (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i < s.toSchemesCurvesNs174.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.schemesCurvesDef_454 i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.schemesCurvesDef_454 (i + 1))]
    (H : (s.toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData)
    (hH : SchemesCurvesNs646 T.base (s.schemesCurvesDef_454 i) (s.ideal i) T.mult H) :
    SchemesCurvesNs646 T.base (s.schemesCurvesDef_454 (i + 1)) (s.ideal (i + 1)) T.mult
      (idealIdealSchemeDef_4 (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i) H) := by
  have hi' : i ≤ s.toSchemesCurvesNs174.length := le_of_lt hi
  have h_eq_hyp_7176 := hf.val_fld_2082 T core_arithmetic_eq_lem_15176 s i hi'
  have h_eq_hyp_4086 := hf.val_fld_2082 T core_arithmetic_eq_lem_15176 s (i + 1) hi
  have : CharZero T.base := core_arithmetic_eq_lem_15176.charZero
  have : AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 i) := h_eq_hyp_7176.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1)) := h_eq_hyp_4086.schemes_curves_eq_lem_40
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.toSchemesCurvesNs174.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_454 i) := by
    rw [← SchemesCurvesNs590.schemes_curves_eq_lem_268]
    infer_instance
  have h_step_hyp_59650 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 i) (s.toSchemesCurvesNs174.center i) (s.boundary i) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact s.schemes_curves_subset_lem i hi
  have key := hf.val_fld_2936 T.base (s.schemesCurvesDef_454 i)
    (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i) (s.boundary i) h_step_hyp_59650
    (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    core_arithmetic_eq_lem_15176.one_le_mult (hf.schemes_curves_le_lem_106 T core_arithmetic_eq_lem_15176 h_step_hyp_30152 s i hi') (s.prop_fld_1038 i hi)
    (s.prop_fld_1732 i hi) H hH
  exact schemes_curves_prop_of_ideal_scheme_lem_350 (SchemesCurvesNs590.schemes_curves_eq_lem_268 s i).symm key

theorem SchemesCurvesNs356.schemes_curves_prop_of_ideal_lem_222 (hf : SchemesCurvesNs356.{u}) {T : SchemesCurvesNs932.{u}}
    (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i < s.toSchemesCurvesNs174.length)
    [AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 i)]
    (H : (s.toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData)
    (N : List (s.toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesNs108 (s.schemesCurvesDef_454 i) (H :: N))
    (h_step_hyp_50910 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 i) (s.toSchemesCurvesNs174.center i) N)
    (h_mem_hyp_2262 : H ≤ s.toSchemesCurvesNs174.center i) :
    SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 i) (s.toSchemesCurvesNs174.center i) (H :: N) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      ((s.toSchemesCurvesNs174.center i).subschemeι ≫ s.schemesCurvesDef_454 i) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact s.schemes_curves_subset_lem_8 i hi
  exact hf.val_fld_4002 T.base (s.schemesCurvesDef_454 i) (s.toSchemesCurvesNs174.center i) H N polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_50910 h_mem_hyp_2262

theorem schemes_curves_le_of_ideal_supp_lem_2 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (IsConvexMeasureExistsPred82 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    ideal_supp_scheme_eq_lem_10 p Z IsConvexMeasureExistsPred82
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have matrix_linear_mem_lem_2216 := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := matrix_linear_mem_lem_2216.mp hle
  rw [hZ'] at h2
  exact h2

theorem SchemesCurvesNs356.schemes_curves_le_of_ideal_supp_lem_4 (hf : SchemesCurvesNs356.{u}) {T : SchemesCurvesNs932.{u}}
    (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i < s.toSchemesCurvesNs174.length)
    (J : (s.toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData)
    (hsupp : ((s.toSchemesCurvesNs174.center i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i))
      ⊆ (J.support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i))) :
    J ≤ s.toSchemesCurvesNs174.center i := by
  have : CharZero T.base := core_arithmetic_eq_lem_15176.charZero
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 i) :=
    (hf.val_fld_2082 T core_arithmetic_eq_lem_15176 s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.toSchemesCurvesNs174.center i).subschemeι ≫ s.schemesCurvesDef_454 i) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact s.schemes_curves_subset_lem_8 i hi
  exact schemes_curves_le_of_ideal_supp_lem_2 (s.schemesCurvesDef_454 i) (s.toSchemesCurvesNs174.center i) J hc hsupp

theorem SchemesCurvesNs356.schemes_curves_prop_lem_380 (hf : SchemesCurvesNs356.{u}) {T : SchemesCurvesNs932.{u}}
    (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) : IsIdealSuppLePred s := by
  intro i hi
  exact fun J hsupp => hf.schemes_curves_le_of_ideal_supp_lem_4 core_arithmetic_eq_lem_15176 s i hi J hsupp

theorem SchemesCurvesNs356.schemes_curves_prop_lem_206 (hf : SchemesCurvesNs356.{u}) {S : SchemesCurvesNs932.{u}}
    (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs) (u : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) :
    IsIdealSuppLePred u.schemesCurvesDef_138 :=
  hf.schemes_curves_prop_lem_380 core_arithmetic_eq_lem_15176 u.schemesCurvesDef_138

end SchemesCurvesNs936
