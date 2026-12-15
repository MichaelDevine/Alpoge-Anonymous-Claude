import Proofs.AbelianHeights.PolynomialRingsNs2312PolynomialRingsNs582
set_option autoImplicit false

namespace MatrixLinearNs2160
open MvPolynomial

def ConvexMeasurePermNs : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.abelianHeightsDef_12 x.rep ≤ 1}.encard ≤ B
def HeightGap : Prop := ∀ N δ d, 2 ≤ δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, x ≠ 0 → ¬ f.CoreArithmeticNs228 x → ε ≤ f.abelianHeightsDef_12 x
noncomputable def size {K : Type} [Field K] [NumberField K] {N δ : ℕ} (g : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ) : ℝ :=
  Height.logHeight fun p : Fin (N + 1) × (Fin (N + 1) → Fin (δ + 1)) => (g.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
def Lang : Prop := ∀ N δ d, 1 ≤ N → 2 ≤ δ → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticAction^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ), (∀ y, g.arithmeticAction (u.1.mulVec y) = u.1.mulVec (f.arithmeticAction y)) ∧ c * (1 + size g) ≤ f.abelianHeightsDef_12 x

end MatrixLinearNs2160
