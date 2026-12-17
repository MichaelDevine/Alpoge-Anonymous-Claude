import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs14
import Mathlib

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_66
open Module aux_sym_4157 Filter

def aux_sym_6674 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.aux_sym_9047 i w f then 𝒮.𝔸.val i (m f a) else 0

def aux_sym_195 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

end aux_sym_5167.V.aux_sym_6479.aux_sym_66
