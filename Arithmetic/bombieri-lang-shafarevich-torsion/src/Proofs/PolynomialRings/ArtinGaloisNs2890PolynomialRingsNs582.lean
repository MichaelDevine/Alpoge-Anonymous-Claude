import Mathlib
set_option autoImplicit false

namespace ArtinGaloisNs2890
open MvPolynomial

structure PolynomialRingsNs582 (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  matrix_linear_eq_zero_lem_812 : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def PolynomialRingsNs582.arithmeticAction (f : PolynomialRingsNs582 K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def PolynomialRingsNs582.CoreArithmeticNs228 (f : PolynomialRingsNs582 K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticAction^[n] x = c • f.arithmeticAction^[m] x
def PolynomialRingsNs582.ConvexMeasureNs2114 (f : PolynomialRingsNs582 K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.arithmeticAction^[n] x = c • x

def IsMvpolyPolyFinrankExistsPred92 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.CoreArithmeticNs228 x → eval x G = 0
def IsFinrankCardLePred : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.ConvexMeasureNs2114 P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def AbelianHeightsNs460 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs582 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.CoreArithmeticNs228 P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end ArtinGaloisNs2890
