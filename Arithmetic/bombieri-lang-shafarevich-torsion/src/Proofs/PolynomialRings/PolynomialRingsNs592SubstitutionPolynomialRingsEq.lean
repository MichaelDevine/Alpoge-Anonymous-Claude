import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs592
open MvPolynomial Arithmetic2.V
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

variable {k : Type} [CommRing k]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x P = aeval (Sum.elim c x) P := by
  rw [abelianHeightsDef_36, aeval_def, algebraMap_int_eq]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1288 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem mvpoly_poly_eq_of_supp_lem {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section SchemesCurvesNs798
variable {γ ι : Type} [Fintype ι]

def mvpolyPolyDerivDef_6 (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, abelianHeightsDef_36 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_334 (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDerivDef_6 c x w (P - Q) = mvpolyPolyDerivDef_6 c x w P - mvpolyPolyDerivDef_6 c x w Q := by
  simp [mvpolyPolyDerivDef_6, sub_mul, Finset.sum_sub_distrib]

theorem mvpoly_poly_eq_zero_lem_278 : mvpolyPolyDerivDef_6 c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [mvpolyPolyDerivDef_6]

theorem mvpoly_poly_deriv_eq_zero_lem_22 (g : γ) : mvpolyPolyDerivDef_6 c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [mvpolyPolyDerivDef_6, pderiv_X]

theorem mvpoly_poly_deriv_eq_lem_244 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    mvpolyPolyDerivDef_6 c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename]
  rfl

theorem deriv_sum_eq_of_mvpoly_poly_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    mvpolyPolyDerivDef_6 c x w (aeval Φ P) = ∑ m, aeval (fun n => abelianHeightsDef_36 c x (Φ n)) (pderiv m P) * mvpolyPolyDerivDef_6 c x w (Φ m) := by
  simp only [mvpolyPolyDerivDef_6, mvpoly_poly_eq_of_supp_lem, map_sum, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_1288, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end SchemesCurvesNs798

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = abelianHeightsDef_36 c x P := by
  rw [subst, polynomial_rings_eq_of_mvpoly_poly_lem_400]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_6 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end Arithmetic2.RelativeForm.PolynomialRingsNs592
