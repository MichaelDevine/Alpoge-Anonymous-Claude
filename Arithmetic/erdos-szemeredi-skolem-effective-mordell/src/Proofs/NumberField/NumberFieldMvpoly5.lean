module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def numberFieldDef_188 : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), auxDef_10038 x → (∀ i, f.auxDef_7416 (x i)) →
      idealLogSumDef_2 x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end aux_sym_5167.AuxNs1607
