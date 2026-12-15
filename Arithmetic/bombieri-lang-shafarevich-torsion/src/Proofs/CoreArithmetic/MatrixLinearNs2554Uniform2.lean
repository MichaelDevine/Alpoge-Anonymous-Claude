import Proofs.AbelianHeights.PolynomialRingsNs2312PolynomialRingsNs582
set_option autoImplicit false

namespace MatrixLinearNs2554

def Uniform2 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.CoreArithmeticNs228 x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def ConvexMeasurePermNs : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | (ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.abelianHeightsDef_12 x.rep ≤ 1}.encard ≤
    (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def HeightGap : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.CoreArithmeticNs228 x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.abelianHeightsDef_12 x

end MatrixLinearNs2554
