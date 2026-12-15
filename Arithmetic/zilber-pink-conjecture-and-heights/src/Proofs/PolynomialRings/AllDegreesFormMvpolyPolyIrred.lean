import Proofs.AbelianHeights.AllDegreesFormDiscrFinrankLog
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

namespace Arithmetic2.AllDegreesForm
open MvPolynomial

private theorem mvpoly_poly_irred_prop_lem (K : Type) [Field K] :
    Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have coeff_ne_zero_of_val_lem : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
    simp [coeff_X, coeff_ne_zero_of_val_lem]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have h := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at h
  · exact isUnit_of_dvd_one (hc ▸ hx _)

private theorem polynomial_rings_dvd_of_mvpoly_poly_lem_6 {K : Type} [Field K] {p q : MvPolynomial (Fin 2) K}
    (f : Fin 2 → K) (hp : eval f p = 0) (hq : eval f q ≠ 0) : ¬ p ∣ q := fun h =>
  hq (zero_dvd_iff.mp (hp ▸ map_dvd (eval f) h))

theorem mvpoly_poly_prop_lem_144 (K : Type) [Field K] :
    Squarefree (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) K) := by
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have matrix_linear_le_lem_662 : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (polynomial_rings_dvd_of_mvpoly_poly_lem_6 ![0, 1] (by simp) (by simp))
  have h0d : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (polynomial_rings_dvd_of_mvpoly_poly_lem_6 ![0, 1] (by simp) (by simp))
  have h_step_hyp_30480 : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h1.isRelPrime_iff_not_dvd.mpr (polynomial_rings_dvd_of_mvpoly_poly_lem_6 ![1, 0] (by simp) (by simp))
  exact squarefree_mul_iff.mpr ⟨h0d.mul_left h_step_hyp_30480,
    squarefree_mul_iff.mpr ⟨matrix_linear_le_lem_662, h0.squarefree, h1.squarefree⟩,
    (mvpoly_poly_irred_prop_lem K).squarefree⟩

end Arithmetic2.AllDegreesForm
