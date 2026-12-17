module
public import Proofs.Polynomial.PolyCoeff5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly2

@[expose] public section

noncomputable section

namespace AuxNs3019

open Real Polynomial aux_sym_4157

def polyCoeffDef_40 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree ≤ n → n ≤ f.natDegree + 1 → ∀ aux_sym_9083 : ℝ, 2 ≤ aux_sym_9083 → (∀ i, |(f.coeff i : ℝ)| ≤ aux_sym_9083) →
      ∀ a b : ℤ, IsCoprime a b → auxDef_426 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ aux_sym_9083 ^ A * |((auxDef_426 n f a b : ℤ) : ℝ)|

def auxDef_12136 : Prop := AuxNs2755.polyCoeffDef_28 → polyCoeffDef_40

end AuxNs3019
