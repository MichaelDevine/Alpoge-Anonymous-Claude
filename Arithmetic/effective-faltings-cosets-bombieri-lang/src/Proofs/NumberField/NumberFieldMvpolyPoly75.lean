module

public import Proofs.NumberField.NumberFieldMvpolyPoly77

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField

namespace AuxNs3739

variable {F : Type} [Field F]

def aux_sym_10904 (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem mvpoly_poly_eq_lem_91 (g : (𝓞 F)[X]) :
    mvpolyPolyFinsetDef_15 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (aux_sym_10904 g.natDegree i) (g.coeff i) := by
  unfold mvpolyPolyFinsetDef_15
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

theorem aux_sym_213 (g : (𝓞 F)[X]) (c : Fin 2 →₀ ℕ) :
    (mvpolyPolyFinsetDef_15 g).coeff c = 0 ∨ (mvpolyPolyFinsetDef_15 g).coeff c = g.coeff (c 0) := by
  rw [mvpoly_poly_eq_lem_91, MvPolynomial.coeff_sum]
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

theorem aux_eq_zero_lem_513 [NumberField F] : aux_sym_5167.aux_sym_349.aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [aux_sym_5167.aux_sym_349.aux_sym_2211, h]

end AuxNs3739

open AuxNs3739 in
theorem aux_lem_19628 : AuxNs3739 := by
  intro F _ _ g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases aux_sym_213 g c with h | h <;> rw [h]
  · rw [aux_eq_zero_lem_513]
    exact h0
  · exact hB _

end aux_sym_5167.AuxNs6011
