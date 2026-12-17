import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs13

section

noncomputable section

namespace aux_sym_4781.AuxNs3157.AuxNs210.AuxNs32
open MvPolynomial

def AuxNs905 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end aux_sym_4781.AuxNs3157.AuxNs210.AuxNs32
