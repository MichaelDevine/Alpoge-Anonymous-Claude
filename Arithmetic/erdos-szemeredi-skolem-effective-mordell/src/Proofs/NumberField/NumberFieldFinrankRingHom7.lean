import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.General.AuxModule12

namespace AuxNs4304

open SchemeGaloisNs

def AuxNs2451 (g d t : ℕ) : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K), Module.finrank ℚ K ≤ d →
  dim A ≤ g → {P : aux_sym_3628 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : AuxStruct92 A | IsOfFinAddOrder P ∧ ∀ s : AuxNs181 K, s • P = P}.encard ≤ t

def computableDef_34 : Prop := (AuxNs2565.AuxNs417 → ∀ g d, ∃ t, AuxNs2451 g d t) ∧
  (AuxNs2565.computableDef_110 → ∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ g d, AuxNs2451 g d (t g d))

end AuxNs4304
