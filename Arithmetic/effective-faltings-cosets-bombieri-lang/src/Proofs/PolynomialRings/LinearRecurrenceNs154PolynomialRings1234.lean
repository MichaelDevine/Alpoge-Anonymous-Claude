module

public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

namespace PolynomialRingsNs1268

variable {F : Type} [Field F]

def polynomialRingsDef_1234 (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem mvpoly_poly_coeff_mem_lem_76 (g : (𝓞 F)[X]) :
    mvpolyPolyCoeffDef_26 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (polynomialRingsDef_1234 g.natDegree i) (g.coeff i) := by
  unfold mvpolyPolyCoeffDef_26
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

theorem coeff_eq_of_mvpoly_poly_lem_10 (g : (𝓞 F)[X]) (c : Fin 2 →₀ ℕ) :
    (mvpolyPolyCoeffDef_26 g).coeff c = 0 ∨ (mvpolyPolyCoeffDef_26 g).coeff c = g.coeff (c 0) := by
  rw [mvpoly_poly_coeff_mem_lem_76, MvPolynomial.coeff_sum]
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

theorem log_height_eq_zero_lem_14 [NumberField F] : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, h]

end PolynomialRingsNs1268

open PolynomialRingsNs1268 in
theorem polynomial_rings_le_lem_1156 : PolynomialRingsNs1268 := by
  intro F _ _ g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases coeff_eq_of_mvpoly_poly_lem_10 g c with h | h <;> rw [h]
  · rw [log_height_eq_zero_lem_14]
    exact h0
  · exact hB _

end Arithmetic2.LinearRecurrenceNs154
