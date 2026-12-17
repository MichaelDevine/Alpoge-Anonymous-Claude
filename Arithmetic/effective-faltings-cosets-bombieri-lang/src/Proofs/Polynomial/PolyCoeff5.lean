module
public import Proofs.Polynomial.PolyPrimeCoprime5
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

noncomputable section

namespace AuxNs3019

open Real Polynomial aux_sym_4157

def auxDef_4386 : Prop :=
  ∃ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ η → ¬ (primeDef_135 (m₁ : ℤ) ∧ primeDef_135 (m₂ : ℤ) ∧ primeDef_135 (m₃ : ℤ))

def polyCoeffDef_14 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = n → ∀ aux_sym_9083 : ℝ, 2 ≤ aux_sym_9083 → (∀ i, |(f.coeff i : ℝ)| ≤ aux_sym_9083) → ∀ a b : ℤ, IsCoprime a b →
      aux_decl_911 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ aux_sym_9083 ^ A * |(aux_decl_911 f a b : ℝ)|

def auxDef_13020 : Prop := AuxNs2755.polyCoeffDef_28 → auxDef_4386

def auxDef_4177 : Prop := AuxNs2755.polyCoeffDef_28 → polyCoeffDef_14

end AuxNs3019
