module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def MatrixLinearNs112 : Prop :=
  (∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AbelianHeightsNs180 F δ, f.PolynomialRingsNs74 → f.IsNcardAbsLePred4 B) → IsFinrankExistsPred76

end Arithmetic2.PolynomialRingsNs518
