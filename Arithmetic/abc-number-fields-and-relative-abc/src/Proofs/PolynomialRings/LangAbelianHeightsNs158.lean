import Proofs.CoreArithmetic.EffectiveFormNextPart2

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Lang
open AbcStatement NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def AbelianHeightsNs158 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), PolynomialRingsNs1488 g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def AbelianHeightsNs174 : Prop := ∀ G G', Lift G G' → IsSumLePred28 G → AbelianHeightsNs158 G'

end Arithmetic2.V.EffectiveForm.Lang
