module
public import Proofs.Polynomial.PolyPrimeCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs4297

theorem coeff_eval_eq_of_poly_lem_12 {f : ℤ[X]} (hf : f.natDegree = 0) (a : ℤ) : f.eval a = f.coeff 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eval_C, coeff_C_zero]

theorem of_prime_lem_156 {c : ℤ} (h : ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ^ 2 ∣ c)) : Squarefree c := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro l hl hdvd
  apply h l hl
  have : ((l * l : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hdvd
  simpa [sq] using this

end AuxNs4297

open AuxNs4297 in
theorem aux_lem_19432 : AuxNs4297 := by
  intro f _ aux_sym_8921 hloc
  have hc : Squarefree (f.coeff 0) := by
    refine of_prime_lem_156 fun l hl => ?_
    obtain ⟨a, -, ha⟩ := hloc l hl
    rwa [coeff_eval_eq_of_poly_lem_12 aux_sym_8921] at ha
  have h_step_10179 : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, coeff_eval_eq_of_poly_lem_12 aux_sym_8921, hc, and_true]
  rw [h_step_10179]
  exact Nat.infinite_setOfPred_prime

end aux_sym_5167.AuxNs6011
