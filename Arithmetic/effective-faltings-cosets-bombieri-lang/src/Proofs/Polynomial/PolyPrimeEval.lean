module
public import Proofs.Polynomial.PolyPrimeLog4

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

def polyPrimeEvalDef_4 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < polySumDef_29 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

end aux_sym_5167.AuxNs6011.AuxNs3439
