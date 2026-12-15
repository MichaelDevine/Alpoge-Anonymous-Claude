module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def IsMvpolyPolyEqPred130 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F), Homogeneous2 σ →
      Fintype.card ι' ≤ g → (∀ i, (σ i).totalDegree ≤ g) → ∀ (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
      P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → P.ArtinGaloisNs2186 σ →
      (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 σ) ∨
        logHeight z ≤ A g * (ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyExistsPred30 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω →
    (∀ j l, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l) →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
      [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
      (z : Fin (r + 1) → F) (y : Fin (r + 1) → F') (P Q : G.CoreArithmeticNs62 E),
      P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → Q.ConvexMeasureNs74 (fun l => algebraMap F' E (y l)) → (P - Q).ArtinGaloisNs2186 σ →
      (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P - Q + b).ArtinGaloisNs2186 σ) ∨
        logHeight z ≤ A g * (ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + logHeight y / finrank F F') +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def abelianHeightsDef_646 (g : ℕ) : ℕ := (g + 2) ^ (4 * g + 16)

end Corollaries.LogCotangent
