import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IdealSchemeStruct34 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    SchemesCurvesNs822 k p A μ →
    (∀ x : ↥P, idealIdealDef_62 A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      SchemesCurvesNs108 p (H₁ :: N) → SchemesCurvesNs108 p (H₂ :: N) →
      SchemesCurvesNs646 k p A μ H₁ → SchemesCurvesNs646 k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ψ₁.base ∧
        IsIdealAbsIdealIffPred2 A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@idealIdealDef_2 k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@idealIdealDef_2 k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂

def IdealSchemeStruct44 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : SchemesCurvesNs590 q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.IsAbsEqPred4 i).IdealSheafData,
        (((u.center i).support : Set ↥(u.IsAbsEqPred4 i)) ⊆ ((J.support : Set ↥(u.IsAbsEqPred4 i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.IsAbsEqPred4 i).IdealSheafData,
        c 0 = (idealIdealDef_2 k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i) * c (i + 1) =
            (c i).comap (u.schemesCurvesDef_78 i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)

namespace SchemesCurvesNs934

structure SchemesCurvesNs278 : Prop where
  val_fld_5690 : IdealSchemeStruct44.{u}
  supp_mem_lem_56 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (s : T.ArtinGaloisNs56) (i : ℕ),
    i < s.length → ∀ x : ↥(s.IsAbsEqPred4 i),
      x ∈ (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))) →
      (s.schemesCurvesDef_52 i).base x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult
  scheme_eq_lem_74 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult →
      SchemesCurvesNs350 T.base q (T.ideal.comap h) T.mult
  schemes_curves_le_of_scheme_lem_70 : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → schemeSchemeDef_8 V ≤ schemeSchemeDef_8 P
  schemes_curves_le_lem_408 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (s : T.ArtinGaloisNs56) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.IsAbsEqPred4 i)
  ideal_supp_scheme_le_lem_2 : IsIdealSchemeEqPred8.{u}
  scheme_fld_20 : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  val_fld_1544 : IdealSchemeStruct34.{u}
  schemes_curves_eq_lem_1760 : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : SchemesCurvesNs174 X')
      (s : SchemesCurvesNs174 X), SchemesCurvesNs566 φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))),
        (s.schemesCurvesDef_52 i).base x ∈ Set.range φ.base) →
      SchemesCurvesNs138 φ s' s
  scheme_fld_14 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.schemesCurvesDef_52 = q → (T.schemeDef_36 Y q h).CoreArithmeticModelNs

end SchemesCurvesNs934

end SchemesCurvesNs936

end
