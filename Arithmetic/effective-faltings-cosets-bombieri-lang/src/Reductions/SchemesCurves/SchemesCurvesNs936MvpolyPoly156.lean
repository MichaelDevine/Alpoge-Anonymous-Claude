import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936MvpolyPolyMvpoly
import Reductions.PolynomialRings.SchemesCurvesNs936MvpolyPoly1020

universe u

namespace SchemesCurvesNs936

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem mvpoly_poly_prop_lem_156 [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.IsStandardSmooth (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v) :=
    mvpoly_poly_prop_lem_70 f v core_arithmetic_eq_lem_15176
  show @Algebra.Smooth _ _ _ _ (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)).toAlgebra
  have h : (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)).toAlgebra =
      (inferInstance : Algebra (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h]
  refine ⟨?_, ?_⟩ <;> infer_instance

theorem mvpoly_poly_prop_lem_338 [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (mvpoly_poly_prop_lem_366 f v core_arithmetic_eq_lem_15176 n hn)

theorem schemes_curves_prop_of_mvpoly_poly_lem_114
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v)))) := by
  have : IsLocalization.Away (mvpolyPolyDef_1020 f v) (MvpolyPolyMvpolyStruct4 f v) := inferInstance
  exact IsOpenImmersion.of_isLocalization (mvpolyPolyDef_1020 f v) ..

instance h_step_hyp_9398
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v)))) :=
  schemes_curves_prop_of_mvpoly_poly_lem_114 f v

theorem prime_eq_of_mvpoly_poly_lem_2
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Set.range ⇑(Spec.map
        (CommRingCat.ofHom (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v)))).base =
      (PrimeSpectrum.basicOpen (mvpolyPolyDef_1020 f v) : Set (PrimeSpectrum (MvpolyPolyMvpolyStruct24 f))) := by
  have h := PrimeSpectrum.localization_away_comap_range (R := MvpolyPolyMvpolyStruct24 f)
    (MvpolyPolyMvpolyStruct4 f v) (mvpolyPolyDef_1020 f v)
  exact h

theorem prime_eq_of_mvpoly_poly_lem
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (Spec.map
        (CommRingCat.ofHom (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v)))).opensRange =
      PrimeSpectrum.basicOpen (mvpolyPolyDef_1020 f v) := by
  apply TopologicalSpace.Opens.ext
  exact prime_eq_of_mvpoly_poly_lem_2 f v

theorem mvpoly_poly_eq_lem_2586
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)) =
      (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v)).comp
        (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f)) :=
  IsScalarTower.algebraMap_eq (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v)

theorem mvpoly_poly_eq_lem_1334
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v))) =
      Spec.map (CommRingCat.ofHom (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct24 f))) := by
  rw [mvpoly_poly_eq_lem_2586 f v, CommRingCat.ofHom_comp, Spec.map_comp]

end SchemesCurvesNs936
