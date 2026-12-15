module
public import Mathlib

@[expose] public section

namespace WittJetPolynomials
variable {σ R : Type*} [CommSemiring R]

theorem coeff_eq_of_mvpoly_poly_lem_16 (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem coeff_eq_of_mvpoly_poly_lem_290 (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) :
    P.coeff a = Q.coeff a :=
  h ▸ rfl
end WittJetPolynomials
