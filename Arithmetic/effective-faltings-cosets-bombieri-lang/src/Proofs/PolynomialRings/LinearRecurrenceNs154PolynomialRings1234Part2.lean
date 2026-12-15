module

public import Proofs.LinearRecurrence.LinearRecurrenceNs154ZmodZmod22

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

namespace PolynomialRingsNs562

def polynomialRingsDef_1234 (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem mvpoly_poly_coeff_mem_lem_66 (g : ℤ[X]) :
    zmodZmodDef_22 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (polynomialRingsDef_1234 g.natDegree i) ((g.coeff i : ℤ) : 𝓞 ℚ) := by
  unfold zmodZmodDef_22
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
  congr 1
  · congr 1
    ext j
    fin_cases j
    · simp [polynomialRingsDef_1234]
    · simp [polynomialRingsDef_1234]
      omega
  · exact mul_one _

theorem coeff_eq_of_mvpoly_poly_lem_10 (g : ℤ[X]) (c : Fin 2 →₀ ℕ) :
    (zmodZmodDef_22 g).coeff c = ((0 : ℤ) : 𝓞 ℚ) ∨ (zmodZmodDef_22 g).coeff c = ((g.coeff (c 0) : ℤ) : 𝓞 ℚ) := by
  rw [mvpoly_poly_coeff_mem_lem_66, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (c 0)]
  · by_cases h : polynomialRingsDef_1234 g.natDegree (c 0) = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    split_ifs with h
    · exfalso
      apply hb
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [polynomialRingsDef_1234] using this
    · rfl
  · intro h
    have : g.natDegree < c 0 := by simpa using h
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]

theorem combinatorics_graph_eq_lem_2140 (z : ℤ) : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((z : 𝓞 ℚ)) = Real.log (max 1 |(z : ℝ)|) := by
  unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
  have : (((z : 𝓞 ℚ)) : ℚ) = (z : ℚ) := rfl
  rw [this, house_intCast, Int.cast_abs]

end PolynomialRingsNs562

open PolynomialRingsNs562 in
theorem polynomial_rings_le_lem_694 : PolynomialRingsNs562 := by
  intro g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases coeff_eq_of_mvpoly_poly_lem_10 g c with h | h <;> rw [h, combinatorics_graph_eq_lem_2140]
  · simpa using h0
  · exact hB _

end Arithmetic2.LinearRecurrenceNs154
