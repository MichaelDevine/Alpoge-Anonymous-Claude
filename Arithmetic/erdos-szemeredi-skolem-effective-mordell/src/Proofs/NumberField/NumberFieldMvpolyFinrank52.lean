module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def AuxNs96 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ),
    f.AuxNs285 → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.auxDef_7416 (u i)) →
      (∀ s, auxDef_10038 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ sumDef_78 (choice f u s)

def AuxNs4317 : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, mvpolyDef_47 G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ), ¬ f.auxDef_2468 B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.auxDef_7416 (u i)) ∧ ∀ s, auxDef_10038 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end aux_sym_5167.AuxNs1607
