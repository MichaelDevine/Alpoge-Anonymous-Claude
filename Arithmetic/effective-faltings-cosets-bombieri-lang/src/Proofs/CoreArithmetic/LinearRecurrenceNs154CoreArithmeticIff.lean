module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154

theorem core_arithmetic_iff_lem_142 : IsLinearRecurrenceIffPred14 := by
  intro n
  unfold IsPrimeNeZeroPred28
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  have key : ∀ p : ℕ, ((p : ℤ) ^ 2 ∣ n ↔ p * p ∣ n.natAbs) := fun p => by
    rw [sq, ← Int.natCast_mul, Int.natCast_dvd]
  constructor
  · intro h
    refine ⟨?_, fun p hp hdvd => h p hp ((key p).1 hdvd)⟩
    rintro rfl
    exact h 2 Nat.prime_two (by simp)
  · rintro ⟨-, h⟩ p hp hdvd
    exact h p hp ((key p).2 hdvd)

end Arithmetic2.LinearRecurrenceNs154
