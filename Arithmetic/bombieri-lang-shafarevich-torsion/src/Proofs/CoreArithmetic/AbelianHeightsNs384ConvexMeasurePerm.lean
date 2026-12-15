import Proofs.AbelianHeights.PolynomialRingsNs2312PolynomialRingsNs582
set_option autoImplicit false

namespace AbelianHeightsNs384

def ConvexMeasurePermNs : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.abelianHeightsDef_12 x.rep ≤ 1}.encard ≤ B

end AbelianHeightsNs384
