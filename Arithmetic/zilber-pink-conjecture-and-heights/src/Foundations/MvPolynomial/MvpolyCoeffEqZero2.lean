module
public import Mathlib

@[expose] public section

namespace aux_sym_6310
variable {σ R : Type*} [CommSemiring R]

theorem aux_lem_572 (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem coeff_eq_of_mvpoly_lem_62 (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) :
    P.coeff a = Q.coeff a :=
  h ▸ rfl
end aux_sym_6310
