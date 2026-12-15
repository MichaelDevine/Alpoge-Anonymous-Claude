module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CoreArithmeticNs2516

theorem prime_coeff_nat_deg_dvd_lem {f : ℤ[X]} (hf : f.natDegree = 0) (a : ℤ) : f.eval a = f.coeff 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eval_C, coeff_C_zero]

theorem core_arithmetic_dvd_of_prime_lem_36 {c : ℤ} (h : ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ^ 2 ∣ c)) : Squarefree c := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro l hl hdvd
  apply h l hl
  have : ((l * l : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hdvd
  simpa [sq] using this

end CoreArithmeticNs2516

open CoreArithmeticNs2516 in
theorem coeff_eq_lem_602 : CoreArithmeticNs2516 := by
  intro f _ IsPolyCoeffNatDegLePred6 hloc
  have hc : Squarefree (f.coeff 0) := by
    refine core_arithmetic_dvd_of_prime_lem_36 fun l hl => ?_
    obtain ⟨a, -, ha⟩ := hloc l hl
    rwa [prime_coeff_nat_deg_dvd_lem IsPolyCoeffNatDegLePred6] at ha
  have h_closed_hyp_32 : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, prime_coeff_nat_deg_dvd_lem IsPolyCoeffNatDegLePred6, hc, and_true]
  rw [h_closed_hyp_32]
  exact Nat.infinite_setOfPred_prime

end Arithmetic2.LinearRecurrenceNs154
