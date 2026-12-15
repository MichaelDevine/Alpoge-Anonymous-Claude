module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def CosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous2 σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
      P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → P.ArtinGaloisNs2186 σ →
      (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 σ) ∨
        logHeight z ≤ A g * (ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + ∑ i, coeffHeight (ρ i) + ∑ i, coeffHeight (σ i) +
          ∑ a, ∑ b, ∑ l, coeffHeight (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent
