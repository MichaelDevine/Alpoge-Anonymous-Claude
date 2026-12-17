module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def AuxNs353 : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AuxNs2124 F δ, f.AuxNs285 → f.auxDef_2468 B) → numberFieldFinrankDef_53

end aux_sym_5167.AuxNs1607
