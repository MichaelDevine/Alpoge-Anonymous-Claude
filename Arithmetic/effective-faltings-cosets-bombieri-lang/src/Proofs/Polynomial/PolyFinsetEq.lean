module
public import Proofs.Polynomial.PolyPrimeLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs4841

theorem poly_eq_lem_202 (f : ℤ[X]) (s : ℤ) : (f.comp (X + C s)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem ne_zero_of_poly_lem_26 {f : ℤ[X]} (hf : f ≠ 0) (s : ℤ) : f.comp (X + C s) ≠ 0 := by
  intro h
  have hl := leadingCoeff_comp (p := f) (q := X + C s) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hl
  exact hf (leadingCoeff_eq_zero.mp hl.symm)

end AuxNs4841

open AuxNs4841 in
theorem aux_lem_7227 : AuxNs4841 := by
  intro f S
  unfold prodDef_37
  by_cases hf : f = 0
  · subst hf
    simp only [zero_comp, Finset.prod_const, natDegree_zero, mul_zero]
    exact Nat.le_zero.mp ((natDegree_pow_le).trans (by simp))
  · rw [natDegree_prod _ _ (fun s _ => ne_zero_of_poly_lem_26 hf s)]
    simp only [poly_eq_lem_202, Finset.sum_const, smul_eq_mul]

end aux_sym_5167.AuxNs6011
