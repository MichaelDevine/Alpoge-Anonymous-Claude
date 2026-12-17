import Mathlib
import Reductions.MvPolynomial.MvpolyMatrixDet2
import Reductions.MvPolynomial.MvpolyDetLocalization

universe u

namespace AuxNs6572

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem scheme_mvpoly_lem_13 [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.IsStandardSmooth (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v) :=
    mvpoly_lem_51 f v aux_sym_6589
  show @Algebra.Smooth _ _ _ _ (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)).toAlgebra
  have h : (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)).toAlgebra =
      (inferInstance : Algebra (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h]
  refine ⟨?_, ?_⟩ <;> infer_instance

theorem scheme_mvpoly_of_card_lem [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (mvpoly_ring_hom_of_card_lem f v aux_sym_6589 n hn)

theorem scheme_alg_hom_of_mvpoly_lem_3
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v)))) := by
  have : IsLocalization.Away (mvpolyDetDef_8 f v) (mvpolyLocalizationDef_3 f v) := inferInstance
  exact IsOpenImmersion.of_isLocalization (mvpolyDetDef_8 f v) ..

instance h_step_8252
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v)))) :=
  scheme_alg_hom_of_mvpoly_lem_3 f v

theorem scheme_alg_hom_of_mvpoly_lem_2
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Set.range ⇑(Spec.map
        (CommRingCat.ofHom (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v)))).base =
      (PrimeSpectrum.basicOpen (mvpolyDetDef_8 f v) : Set (PrimeSpectrum (mvpolyDef_349 f))) := by
  have h := PrimeSpectrum.localization_away_comap_range (R := mvpolyDef_349 f)
    (mvpolyLocalizationDef_3 f v) (mvpolyDetDef_8 f v)
  exact h

theorem scheme_alg_hom_of_mvpoly_lem
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (Spec.map
        (CommRingCat.ofHom (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v)))).opensRange =
      PrimeSpectrum.basicOpen (mvpolyDetDef_8 f v) := by
  apply TopologicalSpace.Opens.ext
  exact scheme_alg_hom_of_mvpoly_lem_2 f v

theorem mvpoly_alg_hom_lem_40
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)) =
      (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v)).comp
        (algebraMap (MvPolynomial τ R) (mvpolyDef_349 f)) :=
  IsScalarTower.algebraMap_eq (MvPolynomial τ R) (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v)

theorem scheme_mvpoly_lem_15
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v))) =
      Spec.map (CommRingCat.ofHom (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (mvpolyDef_349 f))) := by
  rw [mvpoly_alg_hom_lem_40 f v, CommRingCat.ofHom_comp, Spec.map_comp]

end AuxNs6572
