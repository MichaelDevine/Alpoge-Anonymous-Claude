module

public import Proofs.NumberField.NumberFieldMvpolyPoly76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField

namespace AuxNs1768

def aux_sym_10904 (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem mvpoly_poly_eq_lem_77 (g : ℤ[X]) :
    auxDef_618 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (aux_sym_10904 g.natDegree i) ((g.coeff i : ℤ) : 𝓞 ℚ) := by
  unfold auxDef_618
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
  congr 1
  · congr 1
    ext j
    fin_cases j
    · simp [aux_sym_10904]
    · simp [aux_sym_10904]
      omega
  · exact mul_one _

theorem aux_sym_213 (g : ℤ[X]) (c : Fin 2 →₀ ℕ) :
    (auxDef_618 g).coeff c = ((0 : ℤ) : 𝓞 ℚ) ∨ (auxDef_618 g).coeff c = ((g.coeff (c 0) : ℤ) : 𝓞 ℚ) := by
  rw [mvpoly_poly_eq_lem_77, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (c 0)]
  · by_cases h : aux_sym_10904 g.natDegree (c 0) = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    split_ifs with h
    · exfalso
      apply hb
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [aux_sym_10904] using this
    · rfl
  · intro h
    have : g.natDegree < c 0 := by simpa using h
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]

theorem aux_sym_3995 (z : ℤ) : aux_sym_5167.aux_sym_349.aux_sym_2211 ((z : 𝓞 ℚ)) = Real.log (max 1 |(z : ℝ)|) := by
  unfold aux_sym_5167.aux_sym_349.aux_sym_2211
  have : (((z : 𝓞 ℚ)) : ℚ) = (z : ℚ) := rfl
  rw [this, house_intCast, Int.cast_abs]

end AuxNs1768

open AuxNs1768 in
theorem aux_lem_11998 : AuxNs1768 := by
  intro g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases aux_sym_213 g c with h | h <;> rw [h, aux_sym_3995]
  · simpa using h0
  · exact hB _

end aux_sym_5167.AuxNs6011
