module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

private theorem core_arithmetic_dvd_of_prime_coprime_lem {a : ℤ} {l : ℕ} (hl : l.Prime) (h : IsCoprime a l) : ¬ (l : ℤ) ∣ a := by
  intro hdvd
  have hu : IsUnit (l : ℤ) := h.isUnit_of_dvd' hdvd dvd_rfl
  exact hl.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))

theorem core_arithmetic_eq_lem_24494 : IsPrimeCoprimeExistsPred14 := by
  intro f h l hl
  obtain ⟨a, hcop, hsq⟩ := h l hl
  exact ⟨a, core_arithmetic_dvd_of_prime_coprime_lem hl hcop, hsq⟩

end Arithmetic2.LinearRecurrenceNs154
