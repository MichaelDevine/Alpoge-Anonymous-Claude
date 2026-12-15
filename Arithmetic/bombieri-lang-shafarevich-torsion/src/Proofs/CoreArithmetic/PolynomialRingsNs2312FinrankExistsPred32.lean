import Proofs.AbelianHeights.PolynomialRingsNs2312PolynomialRingsNs582
set_option autoImplicit false

namespace PolynomialRingsNs2312

def IsFinrankExistsPred32 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.CoreArithmeticNs228 x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.abelianHeightsDef_12 x

end PolynomialRingsNs2312
