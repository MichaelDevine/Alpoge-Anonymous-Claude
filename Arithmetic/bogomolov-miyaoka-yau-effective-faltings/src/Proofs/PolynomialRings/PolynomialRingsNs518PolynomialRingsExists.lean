module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IsPolynomialRingsExistsPred426 : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : AbelianHeightsNs180 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), IsAbelianHeightsNeZeroPred70 x → (∀ i, f.IsAbelianHeightsExistsPred148 (x i)) →
      IsPrimeSpectrumIdealNormIdealExistsPred46 x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end Arithmetic2.PolynomialRingsNs518
