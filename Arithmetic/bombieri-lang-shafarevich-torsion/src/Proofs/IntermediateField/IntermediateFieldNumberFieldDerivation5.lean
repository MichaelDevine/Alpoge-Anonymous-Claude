import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation10

set_option autoImplicit false

noncomputable section
namespace aux_sym_10004
open IntermediateField aux_sym_10583 AuxNs

def numberFieldDerivationFinrankDef : Prop := ∀ (Ω B : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [Fintype B] (n : ℕ) (D : Fin n → Derivation aux_sym_7787 Ω Ω)
  (y : Fin n → Ω) (u : B → Fin n → Ω), (∀ a b, D a (y b) = if a = b then 1 else 0) → (∀ β, auxDef_7729 D (u β) ≠ 0) →
  (∀ β i, IsAlgebraic (adjoin aux_sym_7787 (Set.range y)) (u β i)) → ∀ ε : ℝ, 0 < ε →
    (∀ β, auxDef_7729 D (u β) ∈ Subfield.closure (Set.range (optionDef_146 y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (optionDef_146 y u))) ∧ ∃ C : ℕ, ∀ (F : Type) [Field F]
      [NumberField F] (z : aux_sym_5167.V.AuxStruct13 Ω F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        aux_sym_5526 (fun w => Real.log (aux_sym_2804 w)) (fun β => z.val (auxDef_7729 D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (optionDef_146 y u o)) +
            C * (Module.finrank ℚ F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr F : ℝ)|)

end aux_sym_10004
