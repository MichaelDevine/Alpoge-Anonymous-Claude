import Mathlib
set_option autoImplicit false

namespace PolynomialRingsNs2312
open MvPolynomial

structure PolynomialRingsNs582 (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  matrix_linear_eq_zero_lem_812 : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def PolynomialRingsNs582.arithmeticAction (f : PolynomialRingsNs582 K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)
def PolynomialRingsNs582.CoreArithmeticNs228 (f : PolynomialRingsNs582 K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticAction^[n] x = c • f.arithmeticAction^[m] x
noncomputable def PolynomialRingsNs582.abelianHeightsDef_12 [NumberField K] (f : PolynomialRingsNs582 K N δ) (x : Fin (N + 1) → K) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Height.logHeight (f.arithmeticAction^[n] x) / (δ : ℝ) ^ n

def IsMvpolyPolyFinrankExistsPred18 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → (c * Module.finrank ℚ K ^ κ : ℕ) * f.abelianHeightsDef_12 x ≤ 1 → eval x G = 0
def IsMvpolyPolyFinrankExistsPred76 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.CoreArithmeticNs228 x → eval x G = 0

end PolynomialRingsNs2312
