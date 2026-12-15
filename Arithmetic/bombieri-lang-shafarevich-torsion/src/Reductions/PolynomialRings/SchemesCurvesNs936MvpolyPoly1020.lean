import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936MvpolyPolyMvpoly

universe u

namespace SchemesCurvesNs936

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

abbrev mvpolyPolyDef_1020 [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) :
    MvpolyPolyMvpolyStruct24 f :=
  mvpolyPolyMvpolyDef_182 f (matrixDef_322 f v).det

abbrev MvpolyPolyMvpolyStruct4 [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) : Type u :=
  Localization.Away (mvpolyPolyDef_1020 f v)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_666 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsUnit (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v) (mvpolyPolyDef_1020 f v)) :=
  IsLocalization.map_units (M := Submonoid.powers (mvpolyPolyDef_1020 f v)) (MvpolyPolyMvpolyStruct4 f v)
    ⟨mvpolyPolyDef_1020 f v, Submonoid.mem_powers _⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_200 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    IsUnit (algebraMap (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v)
      (mvpolyPolyMvpolyDef_236 f v core_arithmetic_eq_lem_15176).jacobian) := by
  rw [det_card_eq_of_mvpoly_poly_lem, map_mul, map_pow, map_neg, map_one]
  exact ((isUnit_one.neg).pow _).mul (polynomial_rings_prop_of_mvpoly_poly_lem_666 f v)

private def mvpolyPolyDef_742 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Algebra.SubmersivePresentation (MvpolyPolyMvpolyStruct24 f) (MvpolyPolyMvpolyStruct4 f v) Unit Unit :=
  Algebra.SubmersivePresentation.localizationAway (S := MvpolyPolyMvpolyStruct4 f v) (r := mvpolyPolyDef_1020 f v)

private def mvpolyPolyMvpolyDef_214 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v) (Unit ⊕ σ) (Unit ⊕ τ) :=
  Algebra.PreSubmersivePresentation.comp (mvpolyPolyDef_742 f v).toPreSubmersivePresentation
    (mvpolyPolyMvpolyDef_236 f v core_arithmetic_eq_lem_15176)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1118 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    IsUnit (mvpolyPolyMvpolyDef_214 f v core_arithmetic_eq_lem_15176).jacobian := by
  rw [mvpolyPolyMvpolyDef_214,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (polynomial_rings_prop_of_mvpoly_poly_lem_200 f v core_arithmetic_eq_lem_15176).mul (mvpolyPolyDef_742 f v).jacobian_isUnit

private def mvpolyPolyCardDef_12 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    Algebra.SubmersivePresentation (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)
      (Unit ⊕ Fin (Fintype.card σ)) (Unit ⊕ Fin (Fintype.card τ)) :=
  Algebra.SubmersivePresentation.reindex
    { toPreSubmersivePresentation := mvpolyPolyMvpolyDef_214 f v core_arithmetic_eq_lem_15176
      jacobian_isUnit := polynomial_rings_prop_of_mvpoly_poly_lem_1118 f v core_arithmetic_eq_lem_15176 }
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin σ).symm)
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin τ).symm)

theorem mvpoly_poly_prop_lem_70 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    Algebra.IsStandardSmooth (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v) := by
  constructor
  exact ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    ⟨mvpolyPolyCardDef_12 f v core_arithmetic_eq_lem_15176⟩⟩

theorem mvpoly_poly_prop_lem_130 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    Algebra.IsStandardSmoothOfRelativeDimension n (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v) := by
  constructor
  refine ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    mvpolyPolyCardDef_12 f v core_arithmetic_eq_lem_15176, ?_⟩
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

theorem mvpoly_poly_prop_lem_118 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) :
    RingHom.IsStandardSmooth (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmooth _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)))
  rw [h]
  exact mvpoly_poly_prop_lem_70 f v core_arithmetic_eq_lem_15176

theorem mvpoly_poly_prop_lem_366
    [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (core_arithmetic_eq_lem_15176 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmoothOfRelativeDimension n _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (MvpolyPolyMvpolyStruct4 f v)))
  rw [h]
  exact mvpoly_poly_prop_lem_130 f v core_arithmetic_eq_lem_15176 n hn

end

end SchemesCurvesNs936
