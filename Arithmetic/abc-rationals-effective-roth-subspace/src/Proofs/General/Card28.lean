import Proofs.NumberField.NumberFieldCard3

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Core
open aux_sym_5167

def cardDef_28 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, AuxStruct12 ι κ φ n s k J₀ Q

end aux_sym_5167.aux_sym_10678.Core
