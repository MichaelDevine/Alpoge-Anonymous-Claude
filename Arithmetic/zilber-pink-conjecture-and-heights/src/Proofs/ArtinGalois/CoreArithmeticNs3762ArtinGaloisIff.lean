import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticIff
import Proofs.CoreArithmetic.CoreArithmeticNs3762CoreArithmeticNs3258
import Proofs.ArtinGalois.ArtinGaloisNs1064LinearRecurrenceNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix

def IsArtinGaloisIffPred56 {p : ℕ} (v : CoreArithmeticNs226 p) : Prop := ∃ u : PolynomialRingsNs1684.ArtinGaloisNs2550 p, ArtinGaloisNs1064.LinearRecurrenceNatNs8 u ∧ ∀ x, x ∈ v.V ↔ u.ν x ≤ 1
def IsPrimeValExistsPred8 (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), s.L = H.L ∧ MatrixLinearNs1452.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ CoreArithmeticNs912 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsArtinGaloisIffPred56 v → ∃ 𝒜 Φ, ArtinGaloisStruct562 v (S.C D) s H 𝒜 Φ 𝒢 c δ ∧ IsCoprimeSumExistsPred 𝒜 r (3 * m) c 𝔱))

end PureShimura.CoreArithmeticNs3762
