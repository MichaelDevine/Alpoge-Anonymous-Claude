import Mathlib
import Reductions.MvPolynomial.MvpolyMatrixDet2

universe u

namespace AuxNs6572

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

abbrev mvpolyDetDef_8 [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) :
    mvpolyDef_349 f :=
  mvpolyAlgHomDef_14 f (matrixDef_117 f v).det

abbrev mvpolyLocalizationDef_3 [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) : Type u :=
  Localization.Away (mvpolyDetDef_8 f v)

theorem alg_hom_of_mvpoly_lem_6 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsUnit (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v) (mvpolyDetDef_8 f v)) :=
  IsLocalization.map_units (M := Submonoid.powers (mvpolyDetDef_8 f v)) (mvpolyLocalizationDef_3 f v)
    ⟨mvpolyDetDef_8 f v, Submonoid.mem_powers _⟩

theorem alg_hom_of_mvpoly_lem_3 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    IsUnit (algebraMap (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v)
      (mvpolyDef_187 f v aux_sym_6589).jacobian) := by
  rw [det_card_eq_of_mvpoly_lem, map_mul, map_pow, map_neg, map_one]
  exact ((isUnit_one.neg).pow _).mul (alg_hom_of_mvpoly_lem_6 f v)

private def mvpolyDef_170 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Algebra.SubmersivePresentation (mvpolyDef_349 f) (mvpolyLocalizationDef_3 f v) Unit Unit :=
  Algebra.SubmersivePresentation.localizationAway (S := mvpolyLocalizationDef_3 f v) (r := mvpolyDetDef_8 f v)

private def mvpolyDef_164 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v) (Unit ⊕ σ) (Unit ⊕ τ) :=
  Algebra.PreSubmersivePresentation.comp (mvpolyDef_170 f v).toPreSubmersivePresentation
    (mvpolyDef_187 f v aux_sym_6589)

private theorem of_mvpoly_lem_460 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    IsUnit (mvpolyDef_164 f v aux_sym_6589).jacobian := by
  rw [mvpolyDef_164,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (alg_hom_of_mvpoly_lem_3 f v aux_sym_6589).mul (mvpolyDef_170 f v).jacobian_isUnit

private def mvpolyCardDef_6 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    Algebra.SubmersivePresentation (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)
      (Unit ⊕ Fin (Fintype.card σ)) (Unit ⊕ Fin (Fintype.card τ)) :=
  Algebra.SubmersivePresentation.reindex
    { toPreSubmersivePresentation := mvpolyDef_164 f v aux_sym_6589
      jacobian_isUnit := of_mvpoly_lem_460 f v aux_sym_6589 }
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin σ).symm)
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin τ).symm)

theorem mvpoly_lem_51 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    Algebra.IsStandardSmooth (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v) := by
  constructor
  exact ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    ⟨mvpolyCardDef_6 f v aux_sym_6589⟩⟩

theorem mvpoly_of_card_lem [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    Algebra.IsStandardSmoothOfRelativeDimension n (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v) := by
  constructor
  refine ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    mvpolyCardDef_6 f v aux_sym_6589, ?_⟩
  rw [Nat.card_eq_fintype_card (α := σ), Nat.card_eq_fintype_card (α := τ)] at hn
  have h1 : Nat.card (Unit ⊕ Fin (Fintype.card σ)) = 1 + Fintype.card σ := by
    rw [Nat.card_sum]
    simp
  have h2 : Nat.card (Unit ⊕ Fin (Fintype.card τ)) = 1 + Fintype.card τ := by
    rw [Nat.card_sum]
    simp
  show Nat.card (Unit ⊕ Fin (Fintype.card σ)) - Nat.card (Unit ⊕ Fin (Fintype.card τ)) = n
  rw [h1, h2]
  omega

theorem mvpoly_ring_hom_lem_6 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) :
    RingHom.IsStandardSmooth (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmooth _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)))
  rw [h]
  exact mvpoly_lem_51 f v aux_sym_6589

theorem mvpoly_ring_hom_of_card_lem
    [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (aux_sym_6589 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmoothOfRelativeDimension n _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (mvpolyLocalizationDef_3 f v)))
  rw [h]
  exact mvpoly_of_card_lem f v aux_sym_6589 n hn

end

end AuxNs6572
