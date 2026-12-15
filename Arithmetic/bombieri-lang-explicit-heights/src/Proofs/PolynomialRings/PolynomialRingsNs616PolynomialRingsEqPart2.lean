import Proofs.PolynomialRings.PolynomialRingsNs616PolynomialRingsEq
import Proofs.MatrixLinear.PolynomialRingsNs616MatrixLinearMem

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs616

open MvPolynomial V.SchemeSetting

theorem polynomial_rings_eq_of_mvpoly_poly_lem_934 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Subsingleton (R →+* B)] (k : A →+* B) (v : σ → A)
    (p : MvPolynomial σ R) : k (aeval v p) = aeval (k ∘ v) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (k.comp (algebraMap R A)) (algebraMap R B)]

@[simp] theorem polynomial_rings_eq_lem_34 {R : Type} (a : R) (v : ℕ → R) : computable_eq_lem_6 a v 0 = a := rfl

@[simp] theorem polynomial_rings_lt_lem {R : Type} (a : R) (v : ℕ → R) (l : ℕ) : computable_eq_lem_6 a v (l + 1) = v l := rfl

theorem polynomial_rings_eq_zero_lem_10 {R S : Type} (k : R → S) (a : R) (v : ℕ → R) :
    k ∘ computable_eq_lem_6 a v = computable_eq_lem_6 (k a) (k ∘ v) := by
  funext l
  cases l <;> rfl

theorem polynomial_rings_eq_lem_3514 {R S : Type} [Zero R] [Zero S] (k : R → S) (hk : k 0 = 0) (T : List ℕ)
    (v : ℕ → R) : k ∘ IsCoreArithmeticExistsPred22 T v = IsCoreArithmeticExistsPred22 T (k ∘ v) := by
  funext l
  simp only [Function.comp_apply, IsCoreArithmeticExistsPred22, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[l]? <;> simp [hk]

theorem poly_eq_of_mvpoly_lem_158 {R : Type} [CommRing R] [i₁ : Algebra ℤ R] [i₂ : Algebra ℤ (Polynomial R)]
    (a : R) (v : ℕ → R) (p : MvPolynomial ℕ ℤ) :
    (aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (v l)) p).eval a = aeval (computable_eq_lem_6 a v) p := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  rw [← Polynomial.coe_evalRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_934, polynomial_rings_eq_zero_lem_10]
  have : (Polynomial.eval a ∘ fun l => Polynomial.C (v l)) = v := by
    funext l
    simp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, this]

theorem poly_deriv_eq_of_mvpoly_lem_54 {R : Type} [CommRing R] [i₂ : Algebra ℤ (Polynomial R)] (v : ℕ → R)
    (p : MvPolynomial ℕ ℤ) :
    Polynomial.derivative (aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (v l)) p) =
      aeval (computable_eq_lem_6 Polynomial.X fun l => Polynomial.C (v l)) (pderiv 0 p) := by
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    cases j with
    | zero => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring
    | succ k => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring

theorem matrix_linear_eq_lem_226 (hC : IsMvpolyPolyDerivIffPred) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : SearchProcedure) :
    p.val x = aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem mvpoly_poly_deriv_eq_lem_174 (hC : IsMvpolyPolyDerivIffPred) (p : SearchProcedure) (l : ℕ) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.tendsto_exists_lem l) = pderiv l (SearchProcedure.val X p) :=
  (hC p p).2.2.2.1 l

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1054 {R : Type} [CommRing R] [i₁ : Algebra ℤ R] (z : ℕ → R) (i : ℕ)
    (T : List ℕ) (p : MvPolynomial ℕ ℤ) :
    aeval (computable_eq_lem_6 (z i) (IsCoreArithmeticExistsPred22 T z)) p = aeval z (bind₁ (computable_eq_lem_6 (X i) (IsCoreArithmeticExistsPred22 T X)) p) := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rw [aeval_bind₁]
  have h : (fun l => aeval z (computable_eq_lem_6 (X i) (IsCoreArithmeticExistsPred22 T (X : ℕ → MvPolynomial ℕ ℤ)) l)) =
      computable_eq_lem_6 (z i) (IsCoreArithmeticExistsPred22 T z) := by
    funext l
    cases l with
    | zero => simp
    | succ l =>
      have := congrFun (polynomial_rings_eq_lem_3514 (aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) (map_zero _) T X) l
      simp only [Function.comp_apply] at this
      have hz : (⇑(aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) ∘ X) = z := by
        funext j
        simp
      rw [polynomial_rings_lt_lem, polynomial_rings_lt_lem, this, hz]
  rw [h]

theorem mvpoly_poly_eq_lem_590 {n : ℕ} (g : MvPolynomial (Fin n) ℚ) :
    aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = map (algebraMap ℚ ℂ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem polynomial_rings_eq_lem_1418 {n : ℕ} (y : Fin n → ℂ) :
    AlgebraicIndependent ℚ fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l :
      MvPowerSeries (Fin n) ℂ) := by
  rw [algebraicIndependent_iff]
  intro g hg
  let t' : Fin n → MvPolynomial (Fin n) ℂ := fun l => MvPolynomial.C (y l) + X l
  let s : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (aeval fun l => X l - MvPolynomial.C (y l)).toRingHom
  have h₁ : ((↑) : MvPolynomial (Fin n) ℂ → MvPowerSeries (Fin n) ℂ) (aeval t' g) = 0 := by
    have h : (⇑MvPolynomial.coeToMvPowerSeries.ringHom ∘ t') =
        fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l : MvPowerSeries (Fin n) ℂ) := by
      funext l
      simp [t']
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, polynomial_rings_eq_of_mvpoly_poly_lem_934, h, hg]
  have h₂ : aeval t' g = 0 := MvPolynomial.coe_injective (Fin n) ℂ
    (by rw [h₁, MvPolynomial.coe_zero])
  have h₃ : aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = 0 := by
    have := congrArg s h₂
    have h : (⇑s ∘ t') = X := by
      funext l
      simp [s, t']
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_934, map_zero, h] at this
  rw [mvpoly_poly_eq_lem_590] at h₃
  exact map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h₃)

end Arithmetic2.SearchHeights.PolynomialRingsNs616
