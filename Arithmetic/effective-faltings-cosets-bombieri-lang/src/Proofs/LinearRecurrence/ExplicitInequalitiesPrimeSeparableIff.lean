module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154PrimeNeZero

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

def IsPrimeSeparableIffPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < sumDef_456 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
