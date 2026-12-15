module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial

def PolynomialRingsNs1216.PolynomialRingsNs1508.IsSubmodulePrimeSubmoduleExistsPred {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) : Prop :=
  ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (∀ t ∈ T, algebraMap k L t ∈ O) →
    ∀ (n : ℕ) (P : G.CoreArithmeticNs62 L) x y, n ≠ 0 → P.ConvexMeasureNs74 x → (n • P).ConvexMeasureNs74 y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def MvpolyPolyStruct344 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 → G.IsSubmodulePrimeSubmoduleExistsPred →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), Homogeneous2 σ →
    ∀ Γ Γ₀ : AddSubgroup (G.CoreArithmeticNs62 E), Γ₀.FG → (∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) →
      ∃ s : Finset (G.CoreArithmeticNs62 E × AddSubgroup (G.CoreArithmeticNs62 E)), ∀ P, (P ∈ Γ ∧ P.ArtinGaloisNs2186 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

end Corollaries.LogCotangent
