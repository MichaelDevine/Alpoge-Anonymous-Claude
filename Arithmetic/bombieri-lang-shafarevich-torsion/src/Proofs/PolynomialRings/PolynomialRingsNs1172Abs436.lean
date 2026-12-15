import Proofs.PolynomialRings.ArtinGaloisNs2890PolynomialRingsNs582
import Proofs.AbelianHeights.PolynomialRingsNs2312PolynomialRingsNs582
set_option autoImplicit false

namespace PolynomialRingsNs1172
open MvPolynomial

def absDef_436 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ absDef_436 k x
def const (n : ℕ) : ℕ := absDef_436 (absDef_436 99 n) 1
def polynomialRingsDef_1234 (N : ℕ) : ℕ := 2 ^ 2 ^ (21 * N + 200)

def IsMvpolyPolyFinrankExistsPred18 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ polynomialRingsDef_1234 N ∧
    ∀ x, x ≠ 0 → (const (N + δ) * Module.finrank ℚ K ^ polynomialRingsDef_1234 N : ℕ) * f.abelianHeightsDef_12 x ≤ 1 → eval x G = 0
def IsMvpolyPolyFinrankExistsPred76 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ polynomialRingsDef_1234 N ∧ ∀ x, x ≠ 0 → f.CoreArithmeticNs228 x → eval x G = 0
def IsFinrankExistsPred32 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : PolynomialRingsNs2312.PolynomialRingsNs582 K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.CoreArithmeticNs228 x → 1 ≤ (δ : ℝ) ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250) * f.abelianHeightsDef_12 x
def IsFinrankCardLePred : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.ConvexMeasureNs2114 P.rep) →
    T.card ≤ const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250
def Uniform2 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.CoreArithmeticNs228 P.rep) →
    T.card ≤ δ ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250)
def AbelianHeightsNs460 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.CoreArithmeticNs228 P.rep) →
    T.card ≤ absDef_436 (absDef_436 (250 * δ) 1) 1 * Module.finrank ℚ K ^ absDef_436 (250 * δ) 1

end PolynomialRingsNs1172
